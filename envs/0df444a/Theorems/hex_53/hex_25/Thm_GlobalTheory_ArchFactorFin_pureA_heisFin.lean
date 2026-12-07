-- Prove2me | Theorems.hex_53.hex_25.Thm_GlobalTheory_ArchFactorFin_pureA_heisFin
-- name    : GlobalTheory.ArchFactorFin.pureA_heisFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:58.606378+00:00
-- url     : https://prove2.me/theorems/53251611-22df-592f-84ad-1df2c7d50333
-- title:
--   Arch Factor Fin: pure A heis Fin
-- statement:
--   The Arch Factor Fin construction uses the pure A heis Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzInfinitePlaceApprox.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzInfinitePlaceApprox.lean#L54-L61

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhatStatement
import Definitions.hex_19.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0Statement
import Definitions.hex_26.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterNontrivialAtFinitePlaceStatement
import Definitions.hex_3a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducibleStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
open GlobalTheory.FinHeis
open scoped Classical Matrix
open GlobalTheory GlobalTheory.ArchFactorFin
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ArchFactorFin.pureA_heisFin (ψ : AddChar (AF F) ℂ) (a b : κ → Af F) (f : (κ → mixedEmbedding.mixedSpace F) → ℂ)
    (g : (κ → Af F) → ℂ) : pureA F f (heisFin F ψ a b g) = heisA F ψ a b (pureA F f g) := by sorry
