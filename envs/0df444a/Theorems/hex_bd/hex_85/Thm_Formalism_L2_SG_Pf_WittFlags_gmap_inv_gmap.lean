-- Prove2me | Theorems.hex_bd.hex_85.Thm_Formalism_L2_SG_Pf_WittFlags_gmap_inv_gmap
-- name    : Formalism.L2.SG.Pf.WittFlags.gmap_inv_gmap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:27.362962+00:00
-- url     : https://prove2.me/theorems/bd8569c6-0fad-55eb-9a95-e48de242ecb1
-- title:
--   Witt Flags: gmap inv gmap
-- statement:
--   The Witt Flags construction uses the gmap inv gmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WittFlags.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WittFlags.lean#L29-L31

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittFlags
import Theorems.hex_d0.hex_13.Thm_Formalism_L2_SG_Pf_gmap_inv_gmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WittFlags
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R K V : Type*} [CommRing R] [Field K] [StarRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

theorem Formalism.L2.SG.Pf.WittFlags.gmap_inv_gmap (a : V ≃ₗ[K] V) (L : Submodule R V) :
    Formalism.HermitianLatticesTheory.gmap a⁻¹ (Formalism.HermitianLatticesTheory.gmap a L) = L := by sorry
