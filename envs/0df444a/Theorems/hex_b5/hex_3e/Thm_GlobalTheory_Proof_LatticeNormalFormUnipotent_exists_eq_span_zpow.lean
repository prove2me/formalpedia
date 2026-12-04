-- Prove2me | Theorems.hex_b5.hex_3e.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_eq_span_zpow
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_eq_span_zpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:16.50334+00:00
-- url     : https://prove2.me/theorems/b53e94fb-155f-5b9f-b630-404003a2ea35
-- title:
--   Lattice Normal Form Unipotent: exists eq span zpow
-- statement:
--   The Lattice Normal Form Unipotent construction uses the exists eq span zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L46-L55

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y]

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_eq_span_zpow {q : O} (hq : Irreducible q) (I : Submodule O F) (hI : I.FG) (h0 : I ≠ ⊥) :
    ∃ e : ℤ, I = Submodule.span O {(algebraMap O F q) ^ e} := by sorry
