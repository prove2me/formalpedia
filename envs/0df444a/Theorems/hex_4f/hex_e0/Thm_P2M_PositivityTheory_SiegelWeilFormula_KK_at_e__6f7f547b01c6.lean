-- Prove2me | Theorems.hex_4f.hex_e0.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_at_e__6f7f547b01c6
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_at_e__6f7f547b01c6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:39.834885+00:00
-- url     : https://prove2.me/theorems/4fe01a37-4e46-5250-a644-7a530e475624
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK at e  6f7f547b01c6: P2 M Positivity Theory Siegel Weil Formula KK at e  6f7f547b01c6
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK at e  6f7f547b01c6 construction uses the P2 M Positivity Theory Siegel Weil Formula KK at e  6f7f547b01c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L149-L150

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_at_e__6f7f547b01c6 {u : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E)} (hu : At (evI F) u) : At (evI F) (d.dd.e u) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«at_e'» := P2M_PositivityTheory_SiegelWeilFormula_KK_at_e__6f7f547b01c6
