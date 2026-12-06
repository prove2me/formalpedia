-- Prove2me | Theorems.hex_c5.hex_db.Thm_GlobalTheory_IdTorus_mem_ratPts_of_isIdTorusElt
-- name    : GlobalTheory.IdTorus.mem_ratPts_of_isIdTorusElt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:46:58.542858+00:00
-- url     : https://prove2.me/theorems/c5db0eff-4328-5782-9ea3-3f3a427aaea7
-- title:
--   Id Torus: mem rat Pts of is Id Torus Elt
-- statement:
--   The Id Torus construction uses the mem rat Pts of is Id Torus Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSplitTorusRationalPoints.lean#L95-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSplitTorusRationalPoints.lean#L95-L151

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_a3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerLast
import Definitions.hex_ba.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPoints
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.IdTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.IdTorus.mem_ratPts_of_isIdTorusElt (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (e : Fin r → Eˣ)
    {a : GAd σ J} (ha : IsIdTorusElt σ J X Y (fun k => Units.map (inclR (F := F) (AF F)).toMonoidHom (e k)) a) :
    a ∈ ratPts σ J := by sorry
