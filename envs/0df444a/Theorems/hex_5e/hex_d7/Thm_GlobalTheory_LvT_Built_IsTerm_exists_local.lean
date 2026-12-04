-- Prove2me | Theorems.hex_5e.hex_d7.Thm_GlobalTheory_LvT_Built_IsTerm_exists_local
-- name    : GlobalTheory.LvT.Built.IsTerm.exists_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:25.624951+00:00
-- url     : https://prove2.me/theorems/5ed75158-469d-5a7d-95ab-539fe8e7aece
-- title:
--   Is Term: exists local
-- statement:
--   The Is Term construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BadPrimeNormPrimeNeLevelPrime.lean#L174-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BadPrimeNormPrimeNeLevelPrime.lean#L174-L213

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_46.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeUnit
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationFinOrderApply
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingIsGoodCyclotomicInvariantReferenceLatti
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Theorems.hex_6f.hex_6b.Thm_Formalism_UG_Final_HeckeUnit
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.IsTerm
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
open GlobalTheory.ColPeriod GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}

theorem GlobalTheory.LvT.Built.IsTerm.exists_local (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S) (hL : L.Ok Ch sel mu cst G m2)
    (hU : MuqUnit cst R u) {i : ℕ} (hi : i < R.m) (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1)) :
    ∃ Φ : rowSG Pr sel mu → Sp X.E (R.N i) → Sp X.E (R.N (i + 1)) → HomE X.E (R.N i) (R.N (i + 1)) → X.K,
      ∀ (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1)),
        (∀ x, xiAt Ch sel mu cst L u i b b' p p' x = phiT X.K p.1.1.deco.1 p'.1.1.deco.1 x *
          ∏ P, Φ P ((frsF sel mu p.1.1 P).symm (repY p.1.2)) ((frsF sel mu p'.1.1 P).symm (repY p'.1.2))
            (inFr (frsF sel mu p.1.1 P) (frsF sel mu p'.1.1 P) x)) ∧
        ∀ (P : rowSG Pr sel mu) (w : HeightOneSpectrum (𝓞 X.K)), ((Pr.T u : ℕ) : 𝓞 X.K) ∈ w.asIdeal →
          AwayAt P.1 w cst.B (stdLat X.E _) (stdLat X.E _)
            (Φ P ((frsF sel mu p.1.1 P).symm (repY p.1.2)) ((frsF sel mu p'.1.1 P).symm (repY p'.1.2))) := by sorry
