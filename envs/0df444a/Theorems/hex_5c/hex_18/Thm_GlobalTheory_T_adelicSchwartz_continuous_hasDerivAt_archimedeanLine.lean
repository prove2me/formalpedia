-- Prove2me | Theorems.hex_5c.hex_18.Thm_GlobalTheory_T_adelicSchwartz_continuous_hasDerivAt_archimedeanLine
-- name    : GlobalTheory.T.adelicSchwartz_continuous_hasDerivAt_archimedeanLine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:49:54.751162+00:00
-- url     : https://prove2.me/theorems/5c1894e2-9c16-533a-b8b7-e11129670a92
-- title:
--   T: adelic Schwartz continuous has Deriv At archimedean Line
-- statement:
--   The T construction uses the adelic Schwartz continuous has Deriv At archimedean Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzContinuousHasDerivAtArchimedeanLinStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzContinuousHasDerivAtArchimedeanLinStatement.lean#L15-L16

import Mathlib
import Definitions.hex_8b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzContinuousHasDerivAtArchimedeanLin
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzContinuousHasDerivAtArchimedeanLinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix ENNReal
open scoped Classical
open GlobalTheory.ArchDecay
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicSchwartz_continuous_hasDerivAt_archimedeanLine : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], ∀ g ∈ schA F κ, Continuous g ∧ ∀ (v : κ → mixedEmbedding.mixedSpace F) (x : κ → AF F) (t : ℝ), HasDerivAt (fun s : ℝ => g (x + fun i => infAd F (s • v i))) (dD F v g (x + fun i => infAd F (t • v i))) t := by sorry
