-- Prove2me | Theorems.hex_66.hex_99.Thm_P2M_GlobalTheory_Dict_Poisson_half_mem__cb2ea63c650b
-- name    : P2M_GlobalTheory_Dict_Poisson_half_mem__cb2ea63c650b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:36.443222+00:00
-- url     : https://prove2.me/theorems/6699f2cb-8d37-5405-8159-a1637793e48a
-- title:
--   P2 M Global Theory Dict Poisson half mem  cb2ea63c650b: P2 M Global Theory Dict Poisson half mem  cb2ea63c650b
-- statement:
--   The P2 M Global Theory Dict Poisson half mem  cb2ea63c650b construction uses the P2 M Global Theory Dict Poisson half mem  cb2ea63c650b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/FourierTranslatesVacuumRootsLevelPoints.lean#L372-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/FourierTranslatesVacuumRootsLevelPoints.lean#L372-L383

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW.TensVac GlobalTheory.SW.TensLat GlobalTheory.SW.Base
open scoped ComplexConjugate Real Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {M N s : ℕ} {Λ : Lt E n} {L : Lt E r} {P Q : Ideal (𝓞 E)}

theorem P2M_GlobalTheory_Dict_Poisson_half_mem__cb2ea63c650b (hΛ : Λ ∈ Vset E n M) {u : Matrix (Fin n) (Fin r) E}
    (hu : u ∈ tens Λ ((Ideal.span {2} * Q) • L)) : (2 : E)⁻¹ • u ∈ tens Λ L := by sorry

alias «GlobalTheory».«Dict».«Poisson».«half_mem'» := P2M_GlobalTheory_Dict_Poisson_half_mem__cb2ea63c650b
