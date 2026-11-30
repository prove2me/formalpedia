-- Prove2me | Theorems.hex_ab.hex_cf.Thm_GlobalTheory_TamCnt_PlaceComp_map_mulVec_eq
-- name    : GlobalTheory.TamCnt.PlaceComp.map_mulVec_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:56:12.201935+00:00
-- url     : https://prove2.me/theorems/abcf0dc7-e6ee-59d2-8499-9e45fca637d7
-- title:
--   Place Comp: map mul Vec eq
-- statement:
--   The Place Comp construction uses the map mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHomMapsCongruenceSubgroup.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHomMapsCongruenceSubgroup.lean#L85-L94

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_2d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHomMapsCongruenceSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt GlobalTheory.TamCnt.PlaceComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}

theorem GlobalTheory.TamCnt.PlaceComp.map_mulVec_eq (v : HeightOneSpectrum (𝓞 F)) (m : Matrix (Fin M) (Fin M) (Af F ⊗[F] E))
    (y : Fin M → Fv F v ⊗[F] E) :
    m.map (piV v) *ᵥ y = fun i => piV v ((m *ᵥ fun j => sTen v (y j)) i) := by sorry
