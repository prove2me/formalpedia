-- Prove2me | Theorems.hex_73.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_affineBruhat_decomposition
-- name    : GroundTheory.Automorphic.GLnLocal.affineBruhat_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:23.375337+00:00
-- url     : https://prove2.me/theorems/73bc0a59-f1f6-515c-9e37-06503fd39261
-- title:
--   GLn Local: affine Bruhat decomposition
-- statement:
--   The GLn Local construction uses the affine Bruhat decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AffineBruhat.lean#L608-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AffineBruhat.lean#L608-L612

import Mathlib
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Matrix DoubleCoset ValuativeRel
open GroundTheory.Automorphic.GLnLocal
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ)
local notation "ϖ" => ((uniformizer F : 𝒪[F]) : F)

theorem GroundTheory.Automorphic.GLnLocal.affineBruhat_decomposition (g : GL (Fin n) F) :
    ∃! w : ExtendedAffineWeyl n,
      g ∈ doubleCoset (affineWeylGL F n w) (iwahori F n) (iwahori F n) := by sorry
