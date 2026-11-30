-- Prove2me | Theorems.hex_74.hex_6e.Thm_LateralTheory_Q_SFewOfCut_prim_map
-- name    : LateralTheory.Q.SFewOfCut.prim_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:41:55.344131+00:00
-- url     : https://prove2.me/theorems/746e05bc-4254-53d9-813d-43a1995db15a
-- title:
--   SFew Of Cut: prim map
-- statement:
--   The SFew Of Cut construction uses the prim map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L100-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L100-L117

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut

theorem LateralTheory.Q.SFewOfCut.prim_map {R k : Type} [CommRing R] [IsDomain R] [Field k] (r : R →+* k) (l ν : ℕ) (hl : l.Prime)
    (hν : 1 ≤ ν) (hr : r l ≠ 0) (ζ : Rˣ) (hζ : IsPrimitiveRoot ζ (l ^ ν)) :
    IsPrimitiveRoot (Units.map (r : R →* k) ζ) (l ^ ν) := by sorry
