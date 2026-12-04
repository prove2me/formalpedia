-- Prove2me | Theorems.hex_6c.hex_d0.Thm_UpperTheory_V_WeylC_coord_hol
-- name    : UpperTheory.V.WeylC.coord_hol
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:43:30.781509+00:00
-- url     : https://prove2.me/theorems/6cd06731-03fb-594f-88b4-8e96e07bb215
-- title:
--   Weyl C: coord hol
-- statement:
--   The Weyl C construction uses the coord hol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L69-L80

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ] [DecidableEq κ]
open Classical

theorem UpperTheory.V.WeylC.coord_hol [IsTotallyComplex E] (τ τ' : E →+* ℂ) :
    (1 / 2 : ℂ) * (coord τ' (atEmb τ 1) - Complex.I * coord τ' (atEmb τ Complex.I)) = if τ' = τ then 1 else 0 := by sorry
