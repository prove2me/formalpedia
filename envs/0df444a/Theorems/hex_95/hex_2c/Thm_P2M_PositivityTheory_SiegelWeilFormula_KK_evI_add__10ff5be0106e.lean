-- Prove2me | Theorems.hex_95.hex_2c.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_evI_add__10ff5be0106e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_evI_add__10ff5be0106e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:55.297764+00:00
-- url     : https://prove2.me/theorems/952ce965-ff18-5c0e-afa1-538495d77664
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK ev I add  10ff5be0106e: P2 M Positivity Theory Siegel Weil Formula KK ev I add  10ff5be0106e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK ev I add  10ff5be0106e construction uses the P2 M Positivity Theory Siegel Weil Formula KK ev I add  10ff5be0106e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L242-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L242-L243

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_evI_add__10ff5be0106e (a b : AF F) : evI F (a + b) = evI F a + evI F b := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«evI_add'» := P2M_PositivityTheory_SiegelWeilFormula_KK_evI_add__10ff5be0106e
