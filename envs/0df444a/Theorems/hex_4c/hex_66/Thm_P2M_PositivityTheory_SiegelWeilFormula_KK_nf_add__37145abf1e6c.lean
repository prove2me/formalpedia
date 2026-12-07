-- Prove2me | Theorems.hex_4c.hex_66.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_nf_add__37145abf1e6c
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_nf_add__37145abf1e6c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:43:18.715071+00:00
-- url     : https://prove2.me/theorems/4c66eba8-ef6b-53cb-9954-39152fb89397
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK nf add  37145abf1e6c: P2 M Positivity Theory Siegel Weil Formula KK nf add  37145abf1e6c
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK nf add  37145abf1e6c construction uses the P2 M Positivity Theory Siegel Weil Formula KK nf add  37145abf1e6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L296-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L296-L296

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_nf_add__37145abf1e6c (a b : d.κ → AF F) : Box.nf (a + b) = Box.nf a + Box.nf b := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«nf_add'» := P2M_PositivityTheory_SiegelWeilFormula_KK_nf_add__37145abf1e6c
