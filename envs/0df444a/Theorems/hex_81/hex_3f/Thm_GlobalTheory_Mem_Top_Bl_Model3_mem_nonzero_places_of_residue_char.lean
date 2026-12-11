-- Prove2me | Theorems.hex_81.hex_3f.Thm_GlobalTheory_Mem_Top_Bl_Model3_mem_nonzero_places_of_residue_char
-- name    : GlobalTheory.Mem.Top.Bl.Model3.mem_nonzero_places_of_residue_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T15:03:58.724669+00:00
-- url     : https://prove2.me/theorems/813f9722-4c6d-56cb-88ad-3dbd176cd185
-- title:
--   Model3: mem nonzero places of residue char
-- statement:
--   The Model3 construction uses the mem nonzero places of residue char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemNonzeroPlacesOfResidueChar.lean#L208-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemNonzeroPlacesOfResidueChar.lean#L208-L217

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ad.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemNonzeroPlacesOfResidueChar
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}

theorem GlobalTheory.Mem.Top.Bl.Model3.mem_nonzero_places_of_residue_char {hX : B.fields.Ok} (z : R3.Dat (w.st Z) w.I hX T Wt) (hk : DV.KapDef (w.D Z)) (v : B.places.Pl) (i : Fin 2)
    (hv : B.places.resChar v = B.host.g i) : v ∈ z.W1 (F0K K.s (w.D Z)) := by sorry
