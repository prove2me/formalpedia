-- Prove2me | Theorems.hex_a8.hex_65.Thm_Formalism_L2_SG_Pf_massS_le_finsum
-- name    : Formalism.L2.SG.Pf.massS_le_finsum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:37:35.935135+00:00
-- url     : https://prove2.me/theorems/a865ffee-c6fd-5b23-b69d-0000245fcd19
-- title:
--   Pf: mass S le finsum
-- statement:
--   The Pf construction uses the mass S le finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L172-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L172-L197

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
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
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}

theorem Formalism.L2.SG.Pf.massS_le_finsum (R : Reps P) (d : Datum P) (hs : Summable (fun t : R.RT d => mu P t.1))
    (S : Term V M r → Prop) {ι : Type} (s : Finset ι) (Si : ι → Term V M r → Prop)
    (h : ∀ t ∈ R.RT d, S t → ∃ i ∈ s, Si i t) : massS R d S ≤ ∑ i ∈ s, massS R d (Si i) := by sorry
