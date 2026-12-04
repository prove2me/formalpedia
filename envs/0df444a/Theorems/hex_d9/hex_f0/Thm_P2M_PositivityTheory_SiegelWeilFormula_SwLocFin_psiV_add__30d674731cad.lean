-- Prove2me | Theorems.hex_d9.hex_f0.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_add__30d674731cad
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_add__30d674731cad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:53:15.499001+00:00
-- url     : https://prove2.me/theorems/d9f0277a-b65c-5363-8eee-5e2f610c38aa
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin psi V add  30d674731cad: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin psi V add  30d674731cad
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin psi V add  30d674731cad construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin psi V add  30d674731cad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L22-L27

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

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_add__30d674731cad (ψ : AddChar (AF F) ℂ) (x y : Fv F v) :
    psiV F ψ v (x + y) = psiV F ψ v x * psiV F ψ v y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«psiV_add'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_add__30d674731cad
