-- Prove2me | Theorems.hex_93.hex_55.Thm_PositivityTheory_SiegelWeilFormula_Place_psi_at
-- name    : PositivityTheory.SiegelWeilFormula.Place.psi_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:06:32.493688+00:00
-- url     : https://prove2.me/theorems/9355346d-3a8f-52d1-8dc3-77c1aeebdaf6
-- title:
--   Place: psi at
-- statement:
--   The Place construction uses the psi at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/CompFinFinOne.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/CompFinFinOne.lean#L102-L106

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactOfUnits
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Place
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Place.psi_at {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (hF : IsTotallyReal F) (w : InfinitePlace F) (a : AF F)
    (hf : finOne F * a = 0) (hw : ∀ u, u ≠ w → InfinitePlace.Completion.extensionEmbedding u (a.1 u) = 0) :
    ψ a = Complex.exp (-(2 * Real.pi * Complex.I) * ((InfinitePlace.Completion.extensionEmbedding w (a.1 w)).re : ℂ)) := by sorry
