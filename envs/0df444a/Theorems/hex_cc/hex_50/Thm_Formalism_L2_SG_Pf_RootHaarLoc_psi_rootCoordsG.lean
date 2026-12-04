-- Prove2me | Theorems.hex_cc.hex_50.Thm_Formalism_L2_SG_Pf_RootHaarLoc_psi_rootCoordsG
-- name    : Formalism.L2.SG.Pf.RootHaarLoc.psi_rootCoordsG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:04:58.678068+00:00
-- url     : https://prove2.me/theorems/cc50ec88-a93f-589d-9fe8-a8bb39093ad5
-- title:
--   Root Haar Loc: psi root Coords G
-- statement:
--   The Root Haar Loc construction uses the psi root Coords G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RootHaarLoc.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RootHaarLoc.lean#L41-L57

import Mathlib
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.BigCellDensity
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RootHaarLoc
variable {k0 r : ℕ} (zz : Fin (2 * r + (k0 + 1) + 1) → ℂ) {Wp' Wq' : Type} [NormedAddCommGroup Wp']
  [InnerProductSpace ℂ Wp'] [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq']
  (Ds : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r Wp' Wq') (hz : Ds.z = zz) (γ : Point ℂ (r + 1))
  {g : Formalism.FourierDecayAlt.B.Mat (k0 + 1) r} (hg : g ∈ Formalism.FourierDecayAlt.B.GV (k0 + 1) r) {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Formalism.QuantumDeterminants.Zhat (k0 + 1) r Ds.z Ds.z' g = Formalism.FourierDecayAlt.C2.monoP (wPt γ) d)
include hz hg hd hZ

theorem Formalism.L2.SG.Pf.RootHaarLoc.psi_rootCoordsG (x : Mt (k0 + 1) r) (hx : Matrix.of x ∈ Formalism.FourierDecayAlt.C6.Rset g) :
    Matrix.of.symm (Formalism.FourierDecayAlt.P.Dx2.Rad.rhoF Ds g (wPt γ) (Tinv γ (rootCoords (k0 + 1) r zz γ x))) = x := by sorry
