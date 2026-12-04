-- Prove2me | Theorems.hex_6d.hex_e0.Thm_GlobalTheory_LvT_Built_ValLat_basis_conj
-- name    : GlobalTheory.LvT.Built.ValLat.basis_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:06:30.092086+00:00
-- url     : https://prove2.me/theorems/6de093e4-8e99-5e49-be1c-ce4e49ff0231
-- title:
--   Val Lat: basis conj
-- statement:
--   The Val Lat construction uses the basis conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemClosureIff.lean#L197-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemClosureIff.lean#L197-L210

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
omit [Fintype ι]

theorem GlobalTheory.LvT.Built.ValLat.basis_conj [StarRing E] (emb : ι → E →+* K) (τ : ι) (w : HeightOneSpectrum (𝓞 K)) (P : HeightOneSpectrum (𝓞 E))
    (h : ∀ x, w.valuation K (emb τ (star x)) ≤ 1 ↔ P.valuation E x ≤ 1) {L : Submodule (𝓞 E) (Fin n → E)}
    (hL : Submodule.IsLattice E L) {g : GL (Fin n) E} (hg : IsBasisAt P L g) :
    IsBasisAt w (dualFr (tauLat emb τ (dual (hStd E n) L))) (Formalism.UG.bc ((emb τ).comp (starRingEnd E)) g) := by sorry
