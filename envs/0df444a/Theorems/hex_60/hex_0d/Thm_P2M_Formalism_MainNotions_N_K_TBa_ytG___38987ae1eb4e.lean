-- Prove2me | Theorems.hex_60.hex_0d.Thm_P2M_Formalism_MainNotions_N_K_TBa_ytG___38987ae1eb4e
-- name    : P2M_Formalism_MainNotions_N_K_TBa_ytG___38987ae1eb4e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:52:07.394611+00:00
-- url     : https://prove2.me/theorems/600dc54f-838b-58eb-a16d-319e28b6a85c
-- title:
--   P2 M Formalism Main Notions N K TBa yt G   38987ae1eb4e: P2 M Formalism Main Notions N K TBa yt G   38987ae1eb4e
-- statement:
--   The P2 M Formalism Main Notions N K TBa yt G   38987ae1eb4e construction uses the P2 M Formalism Main Notions N K TBa yt G   38987ae1eb4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/YtRepZero.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/YtRepZero.lean#L103-L105

import Definitions.hex_1e.hex_33.Def_Formalism_AdmissibleDesigns_ContOfInjY
import Definitions.hex_f5.hex_13.Def_Formalism_AdmissibleDesigns_YtRepZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {Ow : Type} [CommRing Ow] [Algebra Ow LL]
    {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    {e : FractionRing O ≃+* LL} {eO : O ≃+* Ow}
    (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
    {A T' GG : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group GG]
    (r : GG →* A) (χ : GG →* T'ˣ) (E : A) (Dw : Subgroup GG) (eG : ↥Dw ≃* G)

theorem P2M_Formalism_MainNotions_N_K_TBa_ytG___38987ae1eb4e [Module.Finite O A] [NoZeroSMulDivisors O A] (hfd : FiniteDimensional LL (TrV e (MK (O := O) (↥(Ymod r χ E) × O))))
    (hcont : ∀ x, Continuous fun g => ytVG (e := e) r χ E Dw eG g x) :
    (ytG Qp heO r χ E Dw eG hfd hcont).ρ = ytVG (e := e) r χ E Dw eG := by sorry

alias «Formalism».«MainNotions».«N».«K».«TBa».«ytG_ρ» := P2M_Formalism_MainNotions_N_K_TBa_ytG___38987ae1eb4e
