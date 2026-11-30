-- Prove2me | Theorems.hex_c6.hex_b6.Thm_GroundTheory_Global_KummerIndex_isCyclic_kummerExtension_radicalGroup
-- name    : GroundTheory.Global.KummerIndex.isCyclic_kummerExtension_radicalGroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:52:25.934773+00:00
-- url     : https://prove2.me/theorems/c6b6da6a-78e6-5447-a7a5-f8606fcd48bf
-- title:
--   Kummer Index: is Cyclic kummer Extension radical Group
-- statement:
--   The Kummer Index construction uses the is Cyclic kummer Extension radical Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/PowerPlaces.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/PowerPlaces.lean#L67-L70

import Mathlib
import Definitions.hex_f4.hex_f0.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_HasEnoughRootsOfUnityOfRingHom
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_ec.hex_32.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNorms
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh Module
  Filter IntermediateField AdeleBaseChange
open GroundTheory.Global.KummerIndex
variable (K : Type*) [Field K] (p : ℕ)
variable {K p}
variable [Fact p.Prime] [HasEnoughRootsOfUnity K p] (Ω : Type*) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω]

theorem GroundTheory.Global.KummerIndex.isCyclic_kummerExtension_radicalGroup {y : Kˣ} (hy : y ∉ unitsPow K p) :
    IsCyclic Gal(kummerExtension K p Ω (radicalGroup K p y)/K) := by sorry
