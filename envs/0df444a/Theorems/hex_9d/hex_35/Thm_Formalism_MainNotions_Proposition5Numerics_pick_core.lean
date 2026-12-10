-- Prove2me | Theorems.hex_9d.hex_35.Thm_Formalism_MainNotions_Proposition5Numerics_pick_core
-- name    : Formalism.MainNotions.Proposition5Numerics.pick_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:38:02.155487+00:00
-- url     : https://prove2.me/theorems/9d35eec4-2c85-51a4-974c-76126c4a8ea1
-- title:
--   Proposition5 Numerics: pick core
-- statement:
--   The Proposition5 Numerics construction uses the pick core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickCore.lean#L23-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickCore.lean#L23-L165

import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.Proposition5Numerics.pick_core (p : ℕ) [hpF : Fact p.Prime] {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (w : O) (hw2 : w ^ 2 = (p : O))
    (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
    (d : Fin n' → ℕ) (Dn : ℝ) {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dPl dNo : TL J Dt.nL r → ℕ)
    (ka : ZMod J → ℕ → Fin K → ℤ) (rho : TL J Dt.nL r × Fin (r + K) → ℕ)
    (hTP : SignedChainDegreeCondition p O Fr deg Y N₁ G' cP Dt dPl ka) (hBlk : BlockOK Fr p Dt.nL d rho dPl dNo)
    (hDig : DigFacts Fr p O hk Dt.nL d)
    (hgnU : ∀ bn : TL J Dt.nL r × Fin K →₀ ℕ, gamNo Fr p Dt.nL rho bn ≠ 0 ∧ padicValRat p (gamNo Fr p Dt.nL rho bn) = 0)
    (hgpU : ∀ bp : TL J Dt.nL r × Fin r →₀ ℕ, gamPl Fr p Dt.nL rho bp ≠ 0 ∧ padicValRat p (gamPl Fr p Dt.nL rho bp) = 0)
    (hgaeq : ∀ al, algebraMap O (KK O) (Dt.ga al) = ((gamPl Fr p Dt.nL rho al : ℚ) : KK O))
    (e : Module.End (KK O) (MvPolynomial (TL J Dt.nL r × Fin K) (KK O))) (hJPOK : JPOK p O Dt dNo ka e)
    (hNo : NoAt (K := K) p O Fr cP Dt) (hSz : SizeAt (K := K) p Fr Dt.nL d Dn)
    (G : MvPolynomial (TV n' (m + 1)) (KK O)) (hdeg : HasMultideg G d) (hGint : CoefGe p G 0)
    (hMem : MemAt p O hk Fr deg Y N₁ G' cP G)
    (mo0 : TV n' (m + 1) →₀ ℕ) (hmo0 : vK p (G.coeff mo0) = 0) (hmo0d : ∀ s, multideg mo0 s = d s)
    (bp0 : TL J Dt.nL r × Fin r →₀ ℕ) (bn0 : TL J Dt.nL r × Fin K →₀ ℕ)
    (hcoef : ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0).coeff bn0 = G.coeff mo0)
    (hdp : ∀ x, multideg bp0 x = dPl x) (hdn : ∀ x, multideg bn0 x = dNo x)
    (hfact : ((expFact mo0 : ℕ) : ℚ) = ((cstOf Fr p Dt.nL rho dPl dNo : ℕ) : ℚ) *
        ((expFact bp0 : ℕ) : ℚ) * ((expFact bn0 : ℕ) : ℚ) * gamPl Fr p Dt.nL rho bp0 * gamNo Fr p Dt.nL rho bn0)
    (hvle : vBB (O := O) p (e ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0)) ≤
      vBB (O := O) p ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0)) :
    PickAt p O hk Fr deg Y N₁ G' cP d (kapFl p (m + 1) d) Dn G := by sorry
