-- Prove2me | Theorems.hex_a2.hex_4a.Thm_Formalism_IndefR_CxPass_In3_avg_b
-- name    : Formalism.IndefR.CxPass.In3.avg_b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:49:18.055633+00:00
-- url     : https://prove2.me/theorems/a24aa039-298f-5e0a-8f6a-75bd72acca6a
-- title:
--   In3: avg b
-- statement:
--   The In3 construction uses the avg b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L159-L166

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Definitions.hex_ec.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_RowGSurj
import Theorems.hex_9d.hex_30.Thm_Formalism_IndefR_CxPass_In_avg_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
variable {I} {s : ℕ} (hH : I.Hyp s)
include hH

theorem Formalism.IndefR.CxPass.In3.avg_b (hJt : I.PJt) (hρ : I.PRho) (b : Bool) (t : T) :
    ∀ y ∈ (lv (faceOf3 I.A3 ⊥ 1 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) false).abelian₂ t,
      ∃ z ∈ (lv (faceOf3 I.A3 I.P0 I.ψ0 I.P1 I.ψ1 I.Dc I.Sp I.Zsc I.X.zs) b).abelian₂ t,
        (Nat.card (I.lvP b) : K) • (I.epM (I.lvP b) (I.lvψ b) *ᵥ (I.X.rowMat I.cg false t *ᵥ y)) =
          I.X.rowMat I.cg false t *ᵥ (I.Jt b t *ᵥ z) := by sorry
