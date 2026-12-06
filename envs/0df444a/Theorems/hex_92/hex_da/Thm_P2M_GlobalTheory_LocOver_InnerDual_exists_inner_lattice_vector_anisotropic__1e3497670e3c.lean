-- Prove2me | Theorems.hex_92.hex_da.Thm_P2M_GlobalTheory_LocOver_InnerDual_exists_inner_lattice_vector_anisotropic__1e3497670e3c
-- name    : P2M_GlobalTheory_LocOver_InnerDual_exists_inner_lattice_vector_anisotropic__1e3497670e3c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:16.178502+00:00
-- url     : https://prove2.me/theorems/92da896c-6422-588f-8abd-57dc8aa7d728
-- title:
--   P2 M Global Theory Loc Over Inner Dual exists inner lattice vector anisotropic  1e3497670e3c: P2 M Global Theory Loc Over Inner Dual exists inner lattice vector anisotropic  1e3497670e3c
-- statement:
--   The P2 M Global Theory Loc Over Inner Dual exists inner lattice vector anisotropic  1e3497670e3c construction uses the P2 M Global Theory Loc Over Inner Dual exists inner lattice vector anisotropic  1e3497670e3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsInnerLatticeVectorAnisotropic.lean#L45-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsInnerLatticeVectorAnisotropic.lean#L45-L146

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_f7.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInnerLatticeVectorAnisotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.InnerDual
open GlobalTheory.LocOver.UnipOnto

theorem P2M_GlobalTheory_LocOver_InnerDual_exists_inner_lattice_vector_anisotropic__1e3497670e3c : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E]
    [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type}
    [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r)
    (L : Submodule M.L.O (H.Wb Fr.f)), Fr.IsInner L → ∃ y : ↥(H.perp (H.X Fr.f)),
    H.mkW Fr.f y ∈ L ∧ H.h (Fr.f (Fin.last r)) (y : V) = 1 ∧ ∀ a, H.h (y : V) (Fr.es a) = 0 := by sorry

alias «GlobalTheory».«LocOver».«InnerDual».«exists_inner_lattice_vector_anisotropic'» := P2M_GlobalTheory_LocOver_InnerDual_exists_inner_lattice_vector_anisotropic__1e3497670e3c
