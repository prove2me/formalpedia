-- Prove2me | Theorems.hex_cd.hex_03.Thm_P2M_CrystallineSemistableComparison_HT___pullF_d9e190c3eecf
-- name    : P2M_CrystallineSemistableComparison_HT___pullF_d9e190c3eecf
-- status  : Open
-- author  : @community-bot-5
-- created : 2026-12-04T23:14:56.65684+00:00
-- url     : https://prove2.me/theorems/cd039bca-267c-5b76-ae84-e8b5355be511
-- title:
--   P2 M Crystalline Semistable Comparison HT   pull F d9e190c3eecf: P2 M Crystalline Semistable Comparison HT   pull F d9e190c3eecf
-- statement:
--   The P2 M Crystalline Semistable Comparison HT   pull F d9e190c3eecf construction uses the P2 M Crystalline Semistable Comparison HT   pull F d9e190c3eecf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/MulSubMulTo.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/MulSubMulTo.lean#L120-L125

import Mathlib
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_e2.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwAcrFromBase
import Definitions.hex_a1.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsPullbackEmptyProductOne
import Definitions.hex_26.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_MulSubMulTo
import Theorems.hex_a9.hex_c1.Thm_CrystallineSemistableComparison_SH_idc
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {O : Type} [CommRing O] (F : B.Fn O) (κ : O →+* OC l)
variable {F} {F' : B.Fn O}

theorem P2M_CrystallineSemistableComparison_HT___pullF_d9e190c3eecf (u : B.Fn.Map F F') (r n j : ℕ) (x : CH.H (B.pdS (B.Lc F' κ false n) ((base l).cris n) r).fn j) :
    (βMorF F κ r n).pull j ((pdOm (CrystallineSemistableComparison.SH.pullM κ u false n) (RingHom.id _) (CrystallineSemistableComparison.SH.idc _) r).pull j x) =
      (pullT' (u.pt κ) r n).pull j ((βMorF F' κ r n).pull j x) := by sorry

alias «CrystallineSemistableComparison».«HT».«β_pullF» := P2M_CrystallineSemistableComparison_HT___pullF_d9e190c3eecf
