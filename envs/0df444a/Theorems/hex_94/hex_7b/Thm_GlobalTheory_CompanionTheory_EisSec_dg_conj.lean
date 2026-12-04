-- Prove2me | Theorems.hex_94.hex_7b.Thm_GlobalTheory_CompanionTheory_EisSec_dg_conj
-- name    : GlobalTheory.CompanionTheory.EisSec.dg_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:15:34.852959+00:00
-- url     : https://prove2.me/theorems/947bc9ae-a1c5-5b45-bf7c-efa029f9530d
-- title:
--   Eis Sec: dg conj
-- statement:
--   The Eis Sec construction uses the dg conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L70-L78

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EisSec.dg_conj (v : Kˣ) (g : GL (ι ⊕ ι) K) (a b : ι ⊕ ι) :
    (((dg ι v)⁻¹ * g * dg ι v : GL (ι ⊕ ι) K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b =
      Sum.elim (fun _ => 1) (fun _ => ((v⁻¹ : Kˣ) : K)) a * (g : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b *
        Sum.elim (fun _ => 1) (fun _ => (v : K)) b := by sorry
