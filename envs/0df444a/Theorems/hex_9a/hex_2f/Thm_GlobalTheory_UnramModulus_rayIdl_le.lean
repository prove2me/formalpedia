-- Prove2me | Theorems.hex_9a.hex_2f.Thm_GlobalTheory_UnramModulus_rayIdl_le
-- name    : GlobalTheory.UnramModulus.rayIdl_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:28:22.575482+00:00
-- url     : https://prove2.me/theorems/9a2f007a-b732-5753-bdc6-a597a4232ff9
-- title:
--   Unram Modulus: ray Idl le
-- statement:
--   The Unram Modulus construction uses the ray Idl le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsModulusTopOfIsTotallyComplex.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsModulusTopOfIsTotallyComplex.lean#L30-L40

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_03.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsModulusTopOfIsTotallyComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare GlobalTheory.Mem.Chr GlobalTheory.Mem.LocTriv GlobalTheory.RayFromArtin
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.UnramModulus

theorem GlobalTheory.UnramModulus.rayIdl_le {K : Type} [Field K] [NumberField K] (𝔪 : Ideal (𝓞 K)) {U : Subgroup (Ideles K)}
    (ho : IsOpen (U : Set (Ideles K))) (hi : infConn K ≤ U)
    (hu : ∀ v x, IsUnitAt v x → localIdele K v x ∈ U) : rayIdl 𝔪 ≤ U := by sorry
