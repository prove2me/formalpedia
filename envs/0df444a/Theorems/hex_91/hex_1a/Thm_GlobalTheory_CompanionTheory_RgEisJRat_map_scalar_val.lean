-- Prove2me | Theorems.hex_91.hex_1a.Thm_GlobalTheory_CompanionTheory_RgEisJRat_map_scalar_val
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.map_scalar_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:06:13.987487+00:00
-- url     : https://prove2.me/theorems/911a548d-28e7-5a95-80ef-f906090cb4e1
-- title:
--   Rg Eis JRat: map scalar val
-- statement:
--   The Rg Eis JRat construction uses the map scalar val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L140-L147

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisJRat.map_scalar_val (f : E →+* R) (e : Eˣ) :
    ((Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (ι ⊕ ι) e) : GL (ι ⊕ ι) R) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) R) = (f e) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) := by sorry
