-- Prove2me | Theorems.hex_75.hex_6d.Thm_SphereOddDegree_classifyingHomAb_inducedOnRP_naturality
-- name    : SphereOddDegree.classifyingHomAb_inducedOnRP_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:44:12.122939+00:00
-- url     : https://prove2.me/theorems/756de186-25bf-50e8-8a80-9d41d968ae68
-- title:
--   Sphere Odd Degree: classifying Hom Ab induced On RP naturality
-- statement:
--   **Naturality of the abelianized character under a descended odd map.** The
--   descended odd map `fbar = inducedOnRP f hf` acts trivially on the abelianized
--   monodromy classifying character:
--   ```text
--   classifyingHomAb n (fbar x) ∘ Abelianization.map (π₁ map fbar) = classifyingHomAb n x.
--   ```
--   This is the `H₁`-level form of the eventual cohomological identity `fbar^*(α) = α`;
--   it descends `classifyingHom_inducedOnRP_naturality` along `Abelianization.of`
--   using the uniqueness of the abelianized lift.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean#L90-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean#L90-L103

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.classifyingHomAb_inducedOnRP_naturality (n : ℕ) (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) (x : RP n) :
    (classifyingHomAb n (inducedOnRP f hf x)).comp
        (Abelianization.map
          (FundamentalGroup.map ⟨inducedOnRP f hf, (inducedOnRP f hf).continuous⟩ x))
      = classifyingHomAb n x := by sorry
