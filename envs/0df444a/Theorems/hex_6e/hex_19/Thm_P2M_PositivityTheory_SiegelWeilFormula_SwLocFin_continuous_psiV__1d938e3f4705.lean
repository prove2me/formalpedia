-- Prove2me | Theorems.hex_6e.hex_19.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_psiV__1d938e3f4705
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_psiV__1d938e3f4705
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:54:26.213592+00:00
-- url     : https://prove2.me/theorems/6e19fc75-9bfb-5a1c-9989-1767a45f67ad
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin continuous psi V  1d938e3f4705: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin continuous psi V  1d938e3f4705
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin continuous psi V  1d938e3f4705 construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin continuous psi V  1d938e3f4705 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L19-L20

import Definitions.hex_52.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellP
import Definitions.hex_54.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_AdelicCharacterLocalNontrivial
import Definitions.hex_92.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_NontrivialLocalCharacter_ExistsPsiVNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
variable {v}

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_psiV__1d938e3f4705 {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) : Continuous (psiV F ψ v) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«continuous_psiV'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_psiV__1d938e3f4705
