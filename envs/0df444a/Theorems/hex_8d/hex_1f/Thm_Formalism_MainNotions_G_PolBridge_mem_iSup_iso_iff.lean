-- Prove2me | Theorems.hex_8d.hex_1f.Thm_Formalism_MainNotions_G_PolBridge_mem_iSup_iso_iff
-- name    : Formalism.MainNotions.G.PolBridge.mem_iSup_iso_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:47:45.312139+00:00
-- url     : https://prove2.me/theorems/8d1f4e37-4994-571e-aaec-20231ec82f29
-- title:
--   Pol Bridge: mem i Sup iso iff
-- statement:
--   The Pol Bridge construction uses the mem i Sup iso iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L151-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L151-L176

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.PolBridge
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.PolBridge.mem_iSup_iso_iff (Lt : Letters (Fin N)) (S : Set (Fin N))
    (e : (Fin r → ℤ) → Module.End K (MvPolynomial (Fin N × Fin r) K)) (he : ∀ mu, IsIsoProj (glOps K r Lt S) mu (e mu))
    (hdec : ∀ G : MvPolynomial (Fin N × Fin r) K, ∃ T : Finset (Fin r → ℤ),
      G = ∑ mu ∈ T, e mu G ∧ ∀ mu, e mu G ∈ isoSub (glOps K r Lt S) mu)
    (pi : Set (Fin r → ℤ)) (G : MvPolynomial (Fin N × Fin r) K) :
    G ∈ (⨆ lam ∈ pi, isoSub (glOps K r Lt S) lam) ↔ ∀ mu, e mu G ≠ 0 → mu ∈ pi := by sorry
