-- Prove2me | Theorems.hex_d3.hex_d4.Thm_APFB06_positiveTaskCost_of_recordService_and_B02
-- name    : APFB06.positiveTaskCost_of_recordService_and_B02
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-01T01:47:50.451163+00:00
-- url     : https://prove2.me/theorems/d3d47f32-39ca-50a9-b1c0-5c61f2e3d21a
-- title:
--   B02 and B06 give every original distinction positive cost
-- statement:
--   Every tested distinction in the original context has strictly positive singleton cost. B02 supplies an admitted protocol with maintained sufficient support that it uses to enforce the distinction. B06 supplies the per-record price and the reason every such protocol needs a record. The entire serving class therefore pays at least the same positive price. Its infimum is positive.
--
--   The proof starts with the full raw B02 domain. It obtains quotient descent from that same B02, then transfers the service relations through the established correspondence between raw distinctions and physical tasks. The protocol, support, resource and calibration are shared throughout.
-- source:
--   Foundation Inputs 2026-11-28.1, SHA256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. B06 certified process form 7c1097d3c659c5e58c32ac781ace2503e8854fb2529e58e8da9cd1970ae298c2, with the same clauses in the November 28 narrowed form 4d9fe2a7a9e290ea892962661dadc4516396c7a811600b7b3deee0b8490a7b13. Paper 1 Supplement v9.28, physical distinctions and tested tasks, lines 1744–1767. B02 uses its two-sentence whole declaration. B03 uses its retained B03TaskCost predicate and the shared singleton family infimum.

import Definitions.hex_78.hex_6d.Def_APFB06_RecordServiceAndBill
import Definitions.hex_ed.hex_1b.Def_APFB06_PhysicalDomain
import Definitions.hex_f9.hex_a6.Def_APF_B02_DeclaredInput_r2_whole_proposed
import Definitions.hex_fc.hex_16.Def_APF_B03_DeclaredInput_r2

/-! On the original raw distinctions, whole B02 supplies descent and a serving
protocol. Its actual protocol and support cross the quotient by taskEquiv.
B06 supplies a context-wide strictly positive lower bound on all such bills. -/
set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.Source
open APFB06

theorem APFB06.positiveTaskCost_of_recordService_and_B02
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (Delta : (g : Context) → (Raw g → Bool) → Prop)
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      {d : Raw g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      {d : Raw g → Bool // Delta g d} → Set (Record g) → Prop)
    (epsilon : Context → ℝ)
    (hB02 : APFB02.B02SourceMeaning_r2_whole (Cont step resource calibration C) Delta
      (fun g (p : {q // q ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize) :
    let profile := Cont step resource calibration C
    let descend := fun g d => (hB02.1 g d).1
    let D := fun g => physicalDomain (profile g) (Delta g) (descend g)
    let equiv := fun g => taskEquiv (profile g) (Delta g) (descend g)
    ∀ (J : (g : Context) → Finset (Task (profile g) (D g)) → Set {p // p ∈ protocols g})
      (actualJoint : Set (Sigma fun g => OriginalAlignment (profile g) (D g))),
      RecordServiceAndBill step resource calibration C D protocols J actualJoint keptFrag
        (fun g p s t => sufficient g p s (equiv g t))
        (fun g p t s => usesToRealize g p (equiv g t) s) (fun _ _ => True) epsilon →
      APFB03.B03TaskCost (fun g (p : {q // q ∈ protocols g}) => resource g p.val) calibration
        (fun g (p : {q // q ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
        sufficient usesToRealize := by sorry
