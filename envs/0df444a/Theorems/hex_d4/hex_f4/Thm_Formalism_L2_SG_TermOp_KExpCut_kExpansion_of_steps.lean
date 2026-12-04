-- Prove2me | Theorems.hex_d4.hex_f4.Thm_Formalism_L2_SG_TermOp_KExpCut_kExpansion_of_steps
-- name    : Formalism.L2.SG.TermOp.KExpCut.kExpansion_of_steps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:01:16.296492+00:00
-- url     : https://prove2.me/theorems/d4f47aa9-9006-536a-ae1e-30f1cd902476
-- title:
--   KExp Cut: k Expansion of steps
-- statement:
--   The KExp Cut construction uses the k Expansion of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/KExpCut.lean#L773-L789
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/KExpCut.lean#L773-L789

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareSeriesSquareIntegrable
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)

theorem Formalism.L2.SG.TermOp.KExpCut.kExpansion_of_steps [SigmaFinite (Formalism.L2.SG.ProjRows.muInf X.B.I)] (hK : X.LevelSubgroupCharacter) (hKL : X.LevelSubgroupNormalized)
    (hR : FoldReadyX X) (hFB : FundBridge X)
    (hOK : Formalism.L2.SG.WuDecay.FoldOK X u hK) (hOK' : Formalism.L2.SG.WuDecay.FoldOK X u' hK)
    (hin : InHH X u hK) (hin' : InHH X u' hK) (Dt Dt' : Set X.B.I.GA) (hD : IsReps X u Dt) (hD' : IsReps X u' Dt')
    (R : Set X.B.I.GA) (hRt : IsDoubleTransversal (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u') R)
    (Fs : X.B.I.GA → Set X.B.I.GA)
    (hFs : ∀ r ∈ R, IsFundamentalDomain (stab (Srat X u) (Srat X u') r) (Fs r) (X.B.I.muA X.B.μf))
    (FS : Set X.B.I.GA) (hFS : IsFundamentalDomain (Srat X u) FS (X.B.I.muA X.B.μf))
    (Ωs : cs.Cl → Set X.B.I.Ginf) (hΩ : ∀ ρ, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (NOcol F0 cs ρ) (Ωs ρ))
    (hWD : PhWellDef X u hK) (hWD' : PhWellDef X u' hK) (hPM : PserMeas X u' hK)
    (hA : AbsConvT F0 F0' TR cs cs' FdN FdN')
    (hDCS : DCSingle) (hSL : SlabFD F0 cs) (hRG : Regroup F0 F0' cs cs' FdN FdN' hK Dt') :
    KExpansion F0 F0' cs cs' FdN FdN' hK Dt Dt' := by sorry
