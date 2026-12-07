-- Prove2me | Theorems.hex_93.hex_be.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_exists_at__bf8c4b2b4dc8
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_exists_at__bf8c4b2b4dc8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:42.341804+00:00
-- url     : https://prove2.me/theorems/93bed8d6-6c0b-5b78-b0af-aacc7eb13e30
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK exists at  bf8c4b2b4dc8: P2 M Positivity Theory Siegel Weil Formula KK exists at  bf8c4b2b4dc8
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK exists at  bf8c4b2b4dc8 construction uses the P2 M Positivity Theory Siegel Weil Formula KK exists at  bf8c4b2b4dc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L289-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L289-L294

import Definitions.hex_a4.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_KFinOfMem
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ)
variable {d}

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_exists_at__bf8c4b2b4dc8 (ξ : d.κ → mixedEmbedding.mixedSpace F) :
    ∃ v : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E), At (evI F) v ∧ d.dd.e v = (Dense.pt ξ 0, 0) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«exists_at'» := P2M_PositivityTheory_SiegelWeilFormula_KK_exists_at__bf8c4b2b4dc8
