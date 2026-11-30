-- Prove2me | Theorems.hex_7a.hex_45.Thm_GlobalTheory_SelMatrixCompare_smul_resLam
-- name    : GlobalTheory.SelMatrixCompare.smul_resLam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:22:15.69691+00:00
-- url     : https://prove2.me/theorems/7a455322-e861-5bc6-b8fc-6ceba2f6b6cf
-- title:
--   Sel Matrix Compare: smul res Lam
-- statement:
--   The Sel Matrix Compare construction uses the smul res Lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerIffSelmerMatrixAtPrimes.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerIffSelmerMatrixAtPrimes.lean#L105-L108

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

theorem GlobalTheory.SelMatrixCompare.smul_resLam (i : X.Tw) (M : ℕ) (ι : Type) (x : abelian₂ X i M ι) (hx : x ∈ maxLam X i M ι) (b : ResLam X i M ι) :
    x • b = 0 := by sorry
