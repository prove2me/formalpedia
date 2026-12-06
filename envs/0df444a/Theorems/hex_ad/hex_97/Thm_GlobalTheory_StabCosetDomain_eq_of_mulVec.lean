-- Prove2me | Theorems.hex_ad.hex_97.Thm_GlobalTheory_StabCosetDomain_eq_of_mulVec
-- name    : GlobalTheory.StabCosetDomain.eq_of_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:54:38.791063+00:00
-- url     : https://prove2.me/theorems/ad975a4a-0f6d-557a-ae80-db1ee8aa79c7
-- title:
--   Stab Coset Domain: eq of mul Vec
-- statement:
--   The Stab Coset Domain construction uses the eq of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationUnramifiedIdentity.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationUnramifiedIdentity.lean#L33-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.StabCosetDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.StabCosetDomain.eq_of_mulVec {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (h : UA σ J) {x y v : Fin n → E}
    (hx : mat h *ᵥ incV F x = incV F v) (hy : mat h *ᵥ incV F y = incV F v) : x = y := by sorry
