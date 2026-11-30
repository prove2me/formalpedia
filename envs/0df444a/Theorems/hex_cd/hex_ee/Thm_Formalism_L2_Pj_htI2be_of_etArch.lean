-- Prove2me | Theorems.hex_cd.hex_ee.Thm_Formalism_L2_Pj_htI2be_of_etArch
-- name    : Formalism.L2.Pj.htI2be_of_etArch
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:27.484867+00:00
-- url     : https://prove2.me/theorems/cdee326e-36a4-5f3d-b873-1b282790a9f7
-- title:
--   Pj: ht I2be of et Arch
-- statement:
--   The Pj construction uses the ht I2be of et Arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SupNDataOfNonneg.lean#L175-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SupNDataOfNonneg.lean#L175-L196

import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (hL : LawsP T)
variable (j : ℕ) [IsCMField D.host.E] [Fintype (Comp (T.Q.Xo j) T.Q.c)]

theorem Formalism.L2.Pj.htI2be_of_etArch (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (δ : ∀ Z : Comp (T.Q.Xo j) T.Q.c, AddValuation (Om Z) (WithTop ℤ) → Ix (T.Q.Dw j) → ℤ)
    (fn : ∀ σ : T.Q.c.F →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt σ) → Ix (T.Q.Dw j) → ℝ)
    (yP : ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∀ P : Om Z →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt (sgOf P)))
    (Dd N Tn g0 : ℕ) (cc : ℝ) (uL uF uka ude uta1 uta2 : WtR D.host.E)
    (wR : Fin (N + 1) → Rul (T.Q.Xo j) T.Q.c) (jc : Comp (T.Q.Xo j) T.Q.c → Fin (N + 1))
    (np : ℕ) (thpR : Fin np → Rul (T.Q.Xo j) T.Q.c) (n0 : ℕ) (th0R : Fin n0 → Rul (T.Q.Xo j) T.Q.c) (uF0 : WtR D.host.E)
    (nk : ℕ) (thkR : Fin nk → Rul (T.Q.Xo j) T.Q.c) (MR : Set (Rul (T.Q.Xo j) T.Q.c)) (ta1R ta2R : Rul (T.Q.Xo j) T.Q.c)
    (nu : IsDedekindDomain.HeightOneSpectrum (𝓞 T.Q.c.F) → ℝ)
    (ip : (T.Q.c.F →+* ℂ) → (∀ Z : Comp (T.Q.Xo j) T.Q.c, AC Z) → (∀ Z : Comp (T.Q.Xo j) T.Q.c, AC Z) → ℂ)
    (wsize : WTZ D.host.E → ℝ) (DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r : ℝ) (i : ℕ) (η : (recB hL.toLawsCore).Cusp j (wEt D j i)) (th : ℝ)
    (hi : 0 < i) (hcc : 0 ≤ cc) (hfn : FnNe (T.Q.Xo j) T.Q.c fn) (het : NZAt hG η.1)
    (huet : wtZ (wtA (wEt D j i)) (wEt D j i).n = (i * g0) • wtZ ude.1 ude.2)
    (htie : NrmTieU hG fn yP (T.U j) (xiR D) wR uL η.1 (wtA (wEt D j i), (wEt D j i).n))
    (hI2 : I2AtFramePoints (T.U j) (xiR D) wR uL th tableLineDegreeFive DF cc) (harch : EtArch hL th tableLineDegreeTwo j i η) :
    (dataOf hG δ fn yP Dd N Tn i g0 cc uL uF uka ude (wtA (wEt D j i), (wEt D j i).n) uta1 uta2 wR jc np thpR n0 th0R uF0 nk thkR MR η.1 ta1R ta2R nu ip wsize DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r).HeightIntegralBoundEstimate := by sorry
