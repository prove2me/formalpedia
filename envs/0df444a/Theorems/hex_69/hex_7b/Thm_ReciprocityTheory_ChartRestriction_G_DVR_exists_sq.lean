-- Prove2me | Theorems.hex_69.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_sq
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.exists_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:15:12.817025+00:00
-- url     : https://prove2.me/theorems/697b4f1f-59f9-4347-84b4-89382512d7f6
-- title:
--   DVR: exists sq
-- statement:
--   The DVR construction uses the exists sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullGenPf.lean#L52-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullGenPf.lean#L52-L114

import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
set_option maxHeartbeats 800000

theorem ReciprocityTheory.ChartRestriction.G.DVR.exists_sq (hG : GlobalFnsSt) (oa : D.OAct O) (w0 : O) (hw : TraceFormTwistIso D oa w0) (a : O) (N : ℕ)
    (haa : star a * a = ((N + 1 : ℕ) : O)) :
    ∃ s : LB.Gen (LB.LinComb D.P.L (K := Fin 3) ![(𝟙 D.P.A : D.P.A ⟶ D.P.A).left, (oa.onB.act a).left,
        (1 : D.P.A ⟶ D.P.A).left] ![(N + 1 : ℕ), -1, -(N : ℤ)]), s.IsGen ∧
      ∀ (T : Over (Sp R)) (z : T.left) (J), Good D.P.L z J → val s (1 : T ⟶ D.P.A).left z J = 1 := by sorry
