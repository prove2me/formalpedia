-- Prove2me | Theorems.hex_97.hex_78.Thm_LateralTheory_Q_SChainPf_insert_map
-- name    : LateralTheory.Q.SChainPf.insert_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:23.883162+00:00
-- url     : https://prove2.me/theorems/9778336a-8f9d-5cd1-8b4a-433cbe9d3f89
-- title:
--   SChain Pf: insert map
-- statement:
--   The SChain Pf construction uses the insert map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L66-L71

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SChainPf
variable {A : Type} [CommRing A]

theorem LateralTheory.Q.SChainPf.insert_map {G H : Type} [Group G] [Group H] (f : G →* H) (m : ℕ) (i : Fin (m + 1)) (k : G)
    (h : Fin m → G) :
    (fun j => f (Fin.insertNth (α := fun _ => G) i k h j)) =
      Fin.insertNth (α := fun _ => H) i (f k) (fun j => f (h j)) := by sorry
