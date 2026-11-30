-- Prove2me | Theorems.hex_a6.hex_51.Thm_UpperTheory_V_U3_baseLift_map_residue
-- name    : UpperTheory.V.U3.baseLift_map_residue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:38:02.92597+00:00
-- url     : https://prove2.me/theorems/a65174f9-78de-52f0-8cc6-f93b5a960fd9
-- title:
--   U3: base Lift map residue
-- statement:
--   The U3 construction uses the base Lift map residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxDefs.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxDefs.lean#L94-L101

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.U3
open Matrix IsLocalRing UpperTheory.V.Alg
variable {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ] {η : Γ →* ℤˣ}
  {Ψ : Γ →* Oˣ} {R : Type} [CommRing R] [Algebra O R] [IsCO O R]

theorem UpperTheory.V.U3.baseLift_map_residue {G : Type} [Group G] (η : G →* ℤˣ) (Ψ : G →* Oˣ) (g : G) :
    GG.map (residue O) (r0 η Ψ g) = rbar O η Ψ g := by sorry
