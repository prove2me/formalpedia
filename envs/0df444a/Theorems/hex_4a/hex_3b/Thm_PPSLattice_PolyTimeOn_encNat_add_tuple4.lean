-- Prove2me | Theorems.hex_4a.hex_3b.Thm_PPSLattice_PolyTimeOn_encNat_add_tuple4
-- name    : PPSLattice.PolyTimeOn.encNat_add_tuple4
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:20:23.636011+00:00
-- url     : https://prove2.me/theorems/4a3b73aa-0764-51f6-a554-c8dc3b1e4cbb
-- title:
--   Add the unary outputs of two polynomial-time machines on a common tuple
-- statement:
--   Suppose two machines, each running in polynomial time, map the same self-delimiting four-field parameter tuple to their respective unary-encoded natural numbers. There is one polynomial-time machine that maps the same tuple to the unary encoding of the sum. The four tuple fields and the two output functions may be arbitrary.
-- source:
--   Prove2Me Figure 1 and Claim 4.11 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices

import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice

theorem PolyTimeOn.encNat_add_tuple4 {ι : Type} (a b c d : ι → Str) (f g : ι → ℕ)
    (h₁ : PolyTimeOn (fun i => BeyondDS.tup [a i, b i, c i, d i]) (fun i => encNat (f i)))
    (h₂ : PolyTimeOn (fun i => BeyondDS.tup [a i, b i, c i, d i]) (fun i => encNat (g i))) :
    PolyTimeOn (fun i => BeyondDS.tup [a i, b i, c i, d i]) (fun i => encNat (f i + g i)) := by sorry

end PPSLattice
