-- Prove2me | Theorems.hex_b9.hex_09.Thm_GlobalTheory_DefiniteStab_mulVec_mem
-- name    : GlobalTheory.DefiniteStab.mulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:53:51.567758+00:00
-- url     : https://prove2.me/theorems/b9096208-35f0-50ab-8893-40586d5897cf
-- title:
--   Definite Stab: mul Vec mem
-- statement:
--   The Definite Stab construction uses the mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenStabOfDefinite.lean#L194-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenStabOfDefinite.lean#L194-L210

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Theorems.hex_c9.hex_a2.Thm_GlobalTheory_UnitarySwap_mulVec_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
open GlobalTheory GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DefiniteStab.mulVec_mem {n : ℕ} {X : Spc F E n} {c t : E} (hc0 : c ≠ 0) (ht0 : t ≠ 0)
    (hc : ∀ x ∈ X.L, ∀ i j, Pi.single i (c * x j) ∈ X.L) (ht : ∀ k, ∃ o : 𝓞 E, t * Module.finBasis F E k = o)
    {N : Matrix (Fin n) (Fin n) (AE F E)}
    (hN : ∀ i j k, (basA F E).repr (inclR (F := F) (AF F) (t * c)⁻¹ * N i j) k ∈ intFin F)
    {z : Fin n → AE F E} (hz : z ∈ latHat X) : N *ᵥ z ∈ latHat X := by sorry
