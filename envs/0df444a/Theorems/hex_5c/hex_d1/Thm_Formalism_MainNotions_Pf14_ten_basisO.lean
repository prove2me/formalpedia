-- Prove2me | Theorems.hex_5c.hex_d1.Thm_Formalism_MainNotions_Pf14_ten_basisO
-- name    : Formalism.MainNotions.Pf14.ten_basisO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:43:22.037326+00:00
-- url     : https://prove2.me/theorems/5cd1489d-3cb4-5489-8e57-fdb1c88d37b0
-- title:
--   Pf14: ten basis O
-- statement:
--   The Pf14 construction uses the ten basis O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeAdaptedBasis.lean#L82-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeAdaptedBasis.lean#L82-L155

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_cc.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeAdaptedBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model

theorem Formalism.MainNotions.Pf14.ten_basisO (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf]
    {n' m : ℕ} (r : ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ) (hd : IsDominant lam0)
    (gs : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hgs : ∀ s, IsUnit (gs s).det) :
    ∃ (I : Type) (_ : Finite I) (x : Module.Basis I Kf (Vsp Kf lam0)) (π : I → ℤ),
      (∀ i, π i ≤ Ar r lam0) ∧ (∀ i, Ar r lam0 - π i ≤ ordMax r lam0) ∧
      ∀ c : Kf, c ≠ 0 → Submodule.span O (Set.range fun i => c ^ π i • x i) =
        toV lam0 (Hten O lam0 fun s => colSpan O (gs s * lb_D (m + 1) r c)) := by sorry
