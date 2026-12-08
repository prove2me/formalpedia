-- Prove2me | Theorems.hex_79.hex_51.Thm_TCS500_Atlas_TCS6570
-- name    : TCS500.Atlas.TCS6570
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:50.81411+00:00
-- url     : https://prove2.me/theorems/795109db-bfe6-5e70-a25d-0e9de3d7f183
-- title:
--   Scott-continuous lambda models with theory \(\lambda \beta\) (TCS-6570)
-- statement:
--   Do there exist a pointed directed-complete partial order $D$ and Scott-continuous maps $F:D\to[D\to D]$ and $L:[D\to D]\to D$ with $F\circ L=\mathrm{id}_{[D\to D]}$, such that two finite untyped lambda terms have equal interpretations in every environment exactly when they are beta-convertible?
--
--   Terms are built from countably many variables using application $MN$ and abstraction $\lambda x.M$, up to renaming bound variables. Beta-convertibility $=_\beta$ is the least congruence containing $(\lambda x.M)N=_\beta M[N/x]$, using capture-avoiding substitution.
--
--   A directed subset is nonempty and each pair of its elements has an upper bound in the subset. The partial order $D$ has a least element and suprema of all directed subsets. A Scott-continuous function is monotone and preserves directed suprema. The function space $[D\to D]$ contains all such functions ordered pointwise.
--
--   An environment $\rho$ assigns an element of $D$ to each variable. Write $I_\rho(M)$ for the interpretation of a term. Define
--
--
--   $$
--   I_\rho(x)=\rho(x),\qquad I_\rho(MN)=F(I_\rho(M))(I_\rho(N)),\qquad I_\rho(\lambda x.M)=L\bigl(d\mapsto I_{\rho[x:=d]}(M)\bigr).
--   $$
--
--
--   The target is $(\forall\rho,\ I_\rho(M)=I_\rho(N))\iff M=_\beta N$ for every $M,N$. The domain may have arbitrary cardinality and need not be algebraic or effectively presented. Only $F\circ L$ must be the identity. These are set-based models with the full Scott-continuous function space.
--
--   Prove that a pointed dcpo and continuous retraction F,L satisfying the stated exact-theory condition exist, or prove that none exist. A negative answer must cover all such dcpos, without assuming an effective presentation, algebraicity or extensionality.
-- source:
--   TCS-6570, Scott-continuous lambda models with theory \(\lambda \beta\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6570. Furio Honsell Continuously complete CPO models with minimal theory — TLCA Problem 22, Submitted 20 April 2007; continuous completeness and the λβ / λβη alternatives. This card retains the λβ alternative. https://tlca.di.unito.it/opltlca/opltlcasu29.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Models.lean (AtlasA.TCS6570).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS6570 :
    AtlasA.TCS6570 := by sorry
