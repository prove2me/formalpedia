-- Prove2me | Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert
-- name    : Formalism.L2.Col.WmSchw.insert
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:00:45.541904+00:00
-- url     : https://prove2.me/theorems/7c3f2c2d-33c8-5174-a5da-45cd9be276ee
-- title:
--   Wm Schw: insert
-- statement:
--   The Wm Schw construction uses the insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmLemmas.lean#L106-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmLemmas.lean#L106-L143

import Mathlib
import Definitions.hex_d2.hex_fc.Def_Formalism_LocalToGlobal_Columns_UnipotentRightActionFunctionsW
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_d3.hex_f9.Def_Formalism_LocalToGlobal_Columns_MemWmPerp
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {K : Type} [Field K] {a b : ℕ}
open Classical

theorem Formalism.L2.Col.WmSchw.insert {S : Finset (HeightOneSpectrum (𝓞 E))} {Φ : (Sp E a →ₗ[E] Sp E b) → K} (hΦ : WmSchw S Φ)
    (P : HeightOneSpectrum (𝓞 E)) (hP : P ∉ S) {N' : Submodule (𝓞 E) (Sp E a)} {N : Submodule (𝓞 E) (Sp E b)}
    (hN' : Submodule.IsLattice E N') (hN : Submodule.IsLattice E N) :
    WmSchw (insert P S) (fun x => open Classical in if wmIntAt P N' N x then Φ x else 0) := by sorry
