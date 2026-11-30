-- Prove2me | Theorems.hex_63.hex_87.Thm_Formalism_L2_SG_GoodFamilyMass_lset_term
-- name    : Formalism.L2.SG.GoodFamilyMass.lset_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:24:03.403349+00:00
-- url     : https://prove2.me/theorems/6387a92e-14ad-5cd1-930b-71d61808d1cc
-- title:
--   Good Family Mass: lset term
-- statement:
--   The Good Family Mass construction uses the lset term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L405-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L405-L410

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GoodFamilyMass
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}

theorem Formalism.L2.SG.GoodFamilyMass.lset_term {P : FPair H r} {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) :
    (∀ w, w ∈ d.L ↔ w ∈ H.Lset t.abelian₂ P.A.f) ∧ (∀ w, w ∈ d.L' ↔ w ∈ H.Lset t.abelian₂ P.B.f) := by sorry
