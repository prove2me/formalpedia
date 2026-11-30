-- Prove2me | Theorems.hex_91.hex_61.Thm_GlobalTheory_FrameDual_herm_mulVec
-- name    : GlobalTheory.FrameDual.herm_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:09.607589+00:00
-- url     : https://prove2.me/theorems/91615703-23a2-57f0-9153-b5f1fb2445c9
-- title:
--   Frame Dual: herm mul Vec
-- statement:
--   The Frame Dual construction uses the herm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLocalBasisRealSubfield.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLocalBasisRealSubfield.lean#L21-L34

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
open GlobalTheory GlobalTheory.FrameDual
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.FrameDual.herm_mulVec {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (G P : Matrix (Fin r) (Fin r) E) (w z : Fin r → E) :
    herm G (P *ᵥ w) (P *ᵥ z) =
      ((Formalism.UG.cT ((IsCMField.complexConj E).toAlgHom : E →+* E) P * Gᵀ * P) *ᵥ w) ⬝ᵥ
        (fun k => cc (z k)) := by sorry
