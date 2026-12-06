-- Prove2me | Theorems.hex_7f.hex_d9.Thm_GlobalTheory_CompanionTheory_NodeSep_sl_law
-- name    : GlobalTheory.CompanionTheory.NodeSep.sl_law
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:27:50.475479+00:00
-- url     : https://prove2.me/theorems/7fd9ceed-182f-589d-ab82-68ccd430378b
-- title:
--   Node Sep: sl law
-- statement:
--   The Node Sep construction uses the sl law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmVecTranslate.lean#L151-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmVecTranslate.lean#L151-L174

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Definitions.hex_ab.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open GlobalTheory.CompanionTheory.NodeSep PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NodeSep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.NodeSep.sl_law (w : HeightOneSpectrum (𝓞 E)) {φ : Sm E (r + s)}
    (hφ : ∀ (x : BlockIx (r + s) r → Ad E) g, φ.1 (unip x * g) = φ.1 g) (k : Kinf E (r + s))
    {y : GL (Fin (r + s)) (Af E)} (hy : GeneralLinearGroup.map (pLoc E w) y = 1)
    (u : BlockIx (r + s) r → w.adicCompletion E) (m₀ : GLw r w × GLw s w) (g : GLw (r + s) w) (m : GA E r × GA E s) :
    sl k (y * locGL E (r + s) w (unip u * lev (w.adicCompletion E) r s m₀ * g)) φ m =
      ((cc E r s (lw w m₀) : ℂˣ) : ℂ) * sl k (y * locGL E (r + s) w g) φ (m * lw w m₀) := by sorry
