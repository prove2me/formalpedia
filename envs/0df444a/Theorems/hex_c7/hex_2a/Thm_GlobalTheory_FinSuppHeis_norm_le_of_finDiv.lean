-- Prove2me | Theorems.hex_c7.hex_2a.Thm_GlobalTheory_FinSuppHeis_norm_le_of_finDiv
-- name    : GlobalTheory.FinSuppHeis.norm_le_of_finDiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:45:13.518681+00:00
-- url     : https://prove2.me/theorems/c72a89ab-1446-50af-b887-284e09b1675b
-- title:
--   Fin Supp Heis: norm le of fin Div
-- statement:
--   The Fin Supp Heis construction uses the norm le of fin Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFixedBySmallHeisenbergLattice.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFixedBySmallHeisenbergLattice.lean#L12-L16

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDiv
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicityLevelHeightBound
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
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
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.FinSuppHeis

theorem GlobalTheory.FinSuppHeis.norm_le_of_finDiv {F : Type} [Field F] [NumberField F] {N : ℕ} {a : AF F} (h : GlobalTheory.FinSupp.FinDiv F N a)
    (v : HeightOneSpectrum (𝓞 F)) : ‖evFin F v a‖ ≤ ‖(N : Fv F v)‖ := by sorry
