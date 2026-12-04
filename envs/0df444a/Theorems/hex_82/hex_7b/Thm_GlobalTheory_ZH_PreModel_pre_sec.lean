-- Prove2me | Theorems.hex_82.hex_7b.Thm_GlobalTheory_ZH_PreModel_pre_sec
-- name    : GlobalTheory.ZH.PreModel.pre_sec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:20:57.512477+00:00
-- url     : https://prove2.me/theorems/827bd473-1069-5a11-aacb-28d2f3790964
-- title:
--   Pre Model: pre sec
-- statement:
--   The Pre Model construction uses the pre sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/IsFractionRingR.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/IsFractionRingR.lean#L91-L101

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsFractionRingR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreModel
open ReciprocityTheory.ChartRestriction.G.Out Classical GlobalTheory.Points GlobalTheory.TuplePoint
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.ZH.PreModel.pre_sec {S : ThetaSys o Ω} (ρ : S.Real) (c : CubicalStr ρ.P.A ⟨ρ.P.L, ρ.rig, ρ.P.isLB, ρ.rig_gen⟩) :
    (pre ρ c).Sec ∧ abLocus (pre ρ c).G = Set.univ ∧
      ∀ W : (affModel S).Z.Opens, IsProper (pullback.snd (pre ρ c).G.hom W.ι) := by sorry
