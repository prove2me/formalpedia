-- Prove2me | Theorems.hex_c9.hex_f7.Thm_PositivityTheory_SiegelWeilFormula_MOne_zOf_surj
-- name    : PositivityTheory.SiegelWeilFormula.MOne.zOf_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:58:57.631559+00:00
-- url     : https://prove2.me/theorems/c9f7b556-cd94-576a-90d5-882132efa2fb
-- title:
--   MOne: z Of surj
-- statement:
--   The MOne construction uses the z Of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/MassOneCounts/ZOfSurj.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/MassOneCounts/ZOfSurj.lean#L28-L32

import Definitions.hex_8d.hex_63.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_TraceDual
import Definitions.hex_e7.hex_aa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_MassOneCounts_ZOfSurj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.MOne
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.MOne.zOf_surj {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (z : Fv F v ⊗[F] E)
    (hz : z ∈ Rv b v) : ∃ w, zOf b v w = z := by sorry
