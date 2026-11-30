-- Prove2me | Theorems.hex_a5.hex_93.Thm_GlobalTheory_Published_SiegelOneVector_isSchwartzBruhat_of_prod
-- name    : GlobalTheory.Published.SiegelOneVector.isSchwartzBruhat_of_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:48:51.627357+00:00
-- url     : https://prove2.me/theorems/a593c6e1-da16-5ee9-ab52-75e499b20d2a
-- title:
--   Siegel One Vector: is Schwartz Bruhat of prod
-- statement:
--   The Siegel One Vector construction uses the is Schwartz Bruhat of prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/IsSchwartzBruhatOfProd.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/IsSchwartzBruhatOfProd.lean#L85-L88

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_92.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTR
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_d6.hex_e0.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_IsSchwartzBruhatOfProd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelOneVector
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Published.SiegelOneVector.isSchwartzBruhat_of_prod {M n : ℕ} {Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ}
    {Φinf : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ} {Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ}
    (hi : IsSchwartzArch Φinf) (hf : IsSB Φf) (h : IsProdInfFin Φ Φinf Φf) : IsSchwartzBruhat Φ := by sorry
