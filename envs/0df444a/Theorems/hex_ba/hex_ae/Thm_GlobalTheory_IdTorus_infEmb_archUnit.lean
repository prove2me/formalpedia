-- Prove2me | Theorems.hex_ba.hex_ae.Thm_GlobalTheory_IdTorus_infEmb_archUnit
-- name    : GlobalTheory.IdTorus.infEmb_archUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:22:38.311924+00:00
-- url     : https://prove2.me/theorems/baae14b9-092b-5852-a43b-34c6ab352ac9
-- title:
--   Id Torus: inf Emb arch Unit
-- statement:
--   The Id Torus construction uses the inf Emb arch Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitElementIsTorusElement.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitElementIsTorusElement.lean#L15-L25

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_3d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
noncomputable section
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.IdTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.IdTorus.infEmb_archUnit (h : IsCMExt F E σ) {w : InfinitePlace F} (τ : EmbOver E w) (c : ℝ) :
    infEmb τ (compInf F E w (archUnit F E c : AF F ⊗[F] E)) = (Real.exp c : ℂ) := by sorry
