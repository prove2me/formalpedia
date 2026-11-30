-- Prove2me | Theorems.hex_b2.hex_bf.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_ffSer_split
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.ffSer_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:41.73246+00:00
-- url     : https://prove2.me/theorems/b2bf2490-fc82-4846-b803-b896b46041b8
-- title:
--   Up Split: ff Ser split
-- statement:
--   The Up Split construction uses the ff Ser split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L218-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L218-L234

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.ffSer_split (N p m k : ℕ) [hp : Fact p.Prime] (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K) :
    ffSer N p m k ψ x t ζ = (fun n => if n = 0 then 0 else ffPos N p m k ψ x t ζ false n) +
      vp p (ffSer N p m k ψ ((p : ℤ) * x) t ζ) := by sorry
