-- Prove2me | Theorems.hex_7f.hex_5c.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_at_toCols__a880330c8870
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_at_toCols__a880330c8870
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:59.260132+00:00
-- url     : https://prove2.me/theorems/7f5ca6bb-7699-59c6-8933-8d30455d8eda
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK at to Cols  a880330c8870: P2 M Positivity Theory Siegel Weil Formula KK at to Cols  a880330c8870
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK at to Cols  a880330c8870 construction uses the P2 M Positivity Theory Siegel Weil Formula KK at to Cols  a880330c8870 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FirstFrameHalfEqMul.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FirstFrameHalfEqMul.lean#L51-L52

import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Definitions.hex_0b.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FrameBlockPairingSign
import Definitions.hex_47.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FirstFrameHalfEqMul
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
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_at_toCols__a880330c8870 {α β γ : Type} {u : Matrix α (β ⊕ γ) (AE F E)} (hu : At (evI F) u) : At (evI F) u.toCols₂ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«at_toCols₂» := P2M_PositivityTheory_SiegelWeilFormula_KK_at_toCols__a880330c8870
