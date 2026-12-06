-- Prove2me | Theorems.hex_af.hex_c2.Thm_GlobalTheory_ArchLocality_ref_fun
-- name    : GlobalTheory.ArchLocality.ref_fun
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:39:20.433029+00:00
-- url     : https://prove2.me/theorems/afc2a5ae-7cf0-5db7-b866-4340d50fe410
-- title:
--   Arch Locality: ref fun
-- statement:
--   The Arch Locality construction uses the ref fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionUnitaryCompact.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionUnitaryCompact.lean#L57-L73

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_38.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMem
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartzStatement
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_37.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchLocality

theorem GlobalTheory.ArchLocality.ref_fun : ∀ {F : Type} [Field F] [NumberField F] (κ : Type) [Fintype κ],
    ∃ r₀ : (κ → AF F) → ℂ, (∀ x : κ → AF F, (∀ i, (x i).2 = 0) → r₀ x = 1) ∧
      ∀ f : SInf F κ, Rest (evI F) (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) r₀ := by sorry
