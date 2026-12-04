-- Prove2me | Theorems.hex_7d.hex_4f.Thm_Formalism_L2_KerInert_WAP_map_mem_UPts
-- name    : Formalism.L2.KerInert.WAP.map_mem_UPts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:55:30.293631+00:00
-- url     : https://prove2.me/theorems/7d4ff5b9-b142-50b8-b911-88019ede6419
-- title:
--   WAP: map mem UPts
-- statement:
--   The WAP construction uses the map mem UPts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L302-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L302-L317

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.KerInert.WAP.map_mem_UPts {n : ℕ} (R : Type) [CommRing R] [Algebra (fixF E) R]
    (M : Matrix (Fin n) (Fin n) E) (h : M ∈ Matrix.unitaryGroup (Fin n) E) :
    Units.map (RingHom.mapMatrix (PI.UnitaryApproxDefs.inclE (F := fixF E) R)).toMonoidHom (glOf M h) ∈
      PI.UnitaryApproxDefs.UPts (sig E) (1 : Matrix (Fin n) (Fin n) E) R := by sorry
