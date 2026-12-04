-- Prove2me | Theorems.hex_4a.hex_5f.Thm_P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_conj_key__f6dd741dc79e
-- name    : P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_conj_key__f6dd741dc79e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:30.338705+00:00
-- url     : https://prove2.me/theorems/4a5f969a-62d5-5fcb-903b-ffdd44402cda
-- title:
--   P2 M Formalism L2 SG Pf Relative Index Flags conj key  f6dd741dc79e: P2 M Formalism L2 SG Pf Relative Index Flags conj key  f6dd741dc79e
-- statement:
--   The P2 M Formalism L2 SG Pf Relative Index Flags conj key  f6dd741dc79e construction uses the P2 M Formalism L2 SG Pf Relative Index Flags conj key  f6dd741dc79e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/LoUniConjTranspose.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/LoUniConjTranspose.lean#L48-L55

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_fd.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_Development
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
import Definitions.hex_04.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_ExistsUpUni
import Definitions.hex_4f.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_LoUniConjTranspose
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {K : Type*} [Field K] [StarRing K]

theorem P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_conj_key__f6dd741dc79e (l1 l2 v : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    (((l2⁻¹ * v⁻¹ * l1)⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((l2⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) * X * (l2 : Matrix (Fin n) (Fin n) K)) *
        ((l2⁻¹ * v⁻¹ * l1 : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (l1⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) *
        ((v : Matrix (Fin n) (Fin n) K) * X * (v⁻¹ : Matrix.GeneralLinearGroup (Fin n) K)) *
        (l1 : Matrix (Fin n) (Fin n) K) := by sorry

alias «Formalism».«L2».«SG».«Pf».«RelativeIndexFlags».«conj_key'» := P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_conj_key__f6dd741dc79e
