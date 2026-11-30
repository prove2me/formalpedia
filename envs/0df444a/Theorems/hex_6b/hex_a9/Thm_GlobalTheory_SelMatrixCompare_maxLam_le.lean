-- Prove2me | Theorems.hex_6b.hex_a9.Thm_GlobalTheory_SelMatrixCompare_maxLam_le
-- name    : GlobalTheory.SelMatrixCompare.maxLam_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:12:02.787929+00:00
-- url     : https://prove2.me/theorems/6ba900b8-d958-57a6-af42-9057b1c3dfcd
-- title:
--   Sel Matrix Compare: max Lam le
-- statement:
--   The Sel Matrix Compare construction uses the max Lam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerIffSelmerMatrixAtPrimes.lean#L25-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerIffSelmerMatrixAtPrimes.lean#L25-L58

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
open GlobalTheory GlobalTheory.SelMatrixCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)

theorem GlobalTheory.SelMatrixCompare.maxLam_le (i : X.Tw) (M : ℕ) (ι : Type) [Fintype ι] (m : Ideal (abelian₂ X i M ι)) [hm : m.IsMaximal] :
    maxLam X i M ι ≤ m := by sorry
