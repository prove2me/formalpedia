-- Prove2me | Theorems.hex_89.hex_b4.Thm_GL2QFT_Circuits_bruhatFieldCoordinates_uniform
-- name    : GL2QFT.Circuits.bruhatFieldCoordinates_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T00:16:13.508144+00:00
-- url     : https://prove2.me/theorems/89b4953e-a39c-5e8b-aeef-5f454d3a638e
-- title:
--   Reversible Bruhat coordinates for $\mathrm{GL}_2(\mathbb F_q)$ in the polynomial basis
-- statement:
--   In the polynomial-basis model of $\mathbb F_q$, an invertible matrix $M$ can be converted coherently to its Bruhat coordinates with a uniform Clifford+$T$ circuit of size polynomial in $\log q$ and the requested precision. The output stores a coset label $t$, two diagonal field elements $A,E$, and a unipotent coordinate $u$. They satisfy
--   $$
--    M=t\begin{pmatrix} A & uE \\ 0&E\end{pmatrix}.
--   $$
--
--   Write the entries of $M$ in row order as $a,b,c,d$. If $c=0$, the representative is the identity and the circuit writes $(A,E,u)=(a,d,b/d)$. Otherwise put $x=a/c$ and $v=b-xd$. The representative and coordinates are
--   $$
--   t=\begin{pmatrix}x&1\\1&0\end{pmatrix},\qquad
--   (A,E,u)=(c,v,d/v).
--   $$
--
--   Invertibility guarantees that both diagonal entries are nonzero. All three field outputs use additive polynomial-basis coordinates, so this arithmetic step precedes the discrete logarithms needed for the mission's Borel register.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573, §§6.1 and 6.4.3 (Bruhat decomposition and Mackey coset representatives). The field-coordinate formulas are obtained by multiplying the two factors. See also Prove2Me Mackey encoder submission b21c5de7-7614-4c40-845e-0dfba8fad98f by dmitry.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical GL2QFT GL2QFT.Circuits QAlgorithms

theorem GL2QFT.Circuits.bruhatFieldCoordinates_uniform :
    UniformlyImplementsOn (fun _ => True) (fun D => D.inCode)
      (fun D => appendCode (cosetCode D)
        (appendCode (appendCode (fun a : D.Fq => D.tagCode (.inl a))
          (fun d : D.Fq => D.tagCode (.inl d))) (fun u : D.Fq => D.tagCode (.inl u))))
      (fun D => permMat (fun g : D.G =>
        let M : Matrix (Fin 2) (Fin 2) D.Fq := g
        let a := M 0 0
        let b := M 0 1
        let c := M 1 0
        let d := M 1 1
        if c = 0 then (Sum.inl (), ((a, d), b * d⁻¹))
        else
          let x := a * c⁻¹
          let v := b - x * d
          (Sum.inr x, ((c, v), d * v⁻¹)))) := by sorry
