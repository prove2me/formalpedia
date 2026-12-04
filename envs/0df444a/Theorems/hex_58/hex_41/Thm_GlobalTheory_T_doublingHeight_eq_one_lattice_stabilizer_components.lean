-- Prove2me | Theorems.hex_58.hex_41.Thm_GlobalTheory_T_doublingHeight_eq_one_lattice_stabilizer_components
-- name    : GlobalTheory.T.doublingHeight_eq_one_lattice_stabilizer_components
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:10:18.047984+00:00
-- url     : https://prove2.me/theorems/5841b34e-439a-53ee-9191-e5f6fac17524
-- title:
--   T: doubling Height eq one lattice stabilizer components
-- statement:
--   The T construction uses the doubling Height eq one lattice stabilizer components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightEqOneLatticeStabilizerComponentsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightEqOneLatticeStabilizerComponentsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_22.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightEqOneLatticeStabilizerComponents
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_dc.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightEqOneLatticeStabilizerComponentsStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.doublingHeight_eq_one_lattice_stabilizer_components : ∀ (D : D7) (V : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)), IsSelfDualC V Λ → (∀ v, ∀ k ∈ GlobalTheory.AdelicU.stabLoc D.sp.cm.sig V.gram Λ v, GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift.hgtV V Λ v k = 1) ∧ (∀ κ ∈ GfC V, ∀ w, GlobalTheory.AdelicU.projArch D.sp.cm.sig V.gram w κ = 1) ∧ ∀ b ∈ GinfC V, ∀ v, GlobalTheory.AdelicU.proj D.sp.cm.sig V.gram v b = 1 := by sorry
