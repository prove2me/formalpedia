-- Prove2me | Theorems.hex_c0.hex_aa.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_pres_of_aut
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.pres_of_aut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:39:52.224774+00:00
-- url     : https://prove2.me/theorems/c0aa4c6a-45be-5428-9fa7-a98d01ebd5b8
-- title:
--   Stabilizer Index Volumes: pres of aut
-- statement:
--   The Stabilizer Index Volumes construction uses the pres of aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/VolumeIndexBBounded.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/VolumeIndexBBounded.lean#L44-L57

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_af.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexFiniteNonzero
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Definitions.hex_fa.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexAStable
import Definitions.hex_49.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBStable
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Definitions.hex_c0.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBBounded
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {n : ℕ}

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.pres_of_aut (Λ : Submodule (𝓞 E) S.V) (f : Fin n → S.V) (s : S.V ≃ₗ[E] S.V)
    (hs : Formalism.HermitianLatticesTheory.gmap s Λ = Λ) (uu : Matrix (Fin n) (Fin n) E) (hu : ∀ b, s (f b) = ∑ c, uu c b • f c)
    (hdet : IsUnit uu.det) : Pres Λ f uu ∧ Pres Λ f uu⁻¹ := by sorry
