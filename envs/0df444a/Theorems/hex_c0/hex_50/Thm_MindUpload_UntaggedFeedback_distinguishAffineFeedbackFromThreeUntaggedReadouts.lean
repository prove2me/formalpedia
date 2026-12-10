-- Prove2me | Theorems.hex_c0.hex_50.Thm_MindUpload_UntaggedFeedback_distinguishAffineFeedbackFromThreeUntaggedReadouts
-- name    : MindUpload.UntaggedFeedback.distinguishAffineFeedbackFromThreeUntaggedReadouts
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T16:21:44.125715+00:00
-- url     : https://prove2.me/theorems/c0503152-cc55-5acb-9405-1b6c3cbf141d
-- title:
--   When three unlabeled feedback readings identify an affine response
-- statement:
--   A synthetic closed-loop validation assay holds the controller design fixed and changes only a known scalar feedback gain, using distinct gain settings $x<y<z$. In a local affine model the scalar readout at gain $g$ is $f(g)=a g+b$, with $a\ne 0$. A comparison model is $h(g)=u g+v$, with $u\ne 0$. The gain labels have been lost from the three exact output readings, but the settings and all output values survived. Because both maps are nonconstant, treating the readings as a set loses no multiplicity information.
--
--   Prove that
--   $$
--   \{f(x),f(y),f(z)\}=\{h(x),h(y),h(z)\}
--   $$
--   if and only if $(u,v)=(a,b)$ or $x+z=2y$ and $(u,v)=(-a,b+a(x+z))$. In particular, uneven spacing identifies the affine response, whereas equal spacing can leave a sign ambiguity in its sensitivity. This is an exact check of how much information the condition labels carry for this toy benchmark. It does not address stochastic noise, non-affine responses, controller stability, or biological identification. In Lean, `sameReadouts` is equality of the sets expressed through membership.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Real.Basic

namespace MindUpload.UntaggedFeedback

def sameReadouts (p q r P Q R : ℝ) : Prop :=
  ∀ v : ℝ, (v=p ∨ v=q ∨ v=r) ↔ (v=P ∨ v=Q ∨ v=R)

theorem distinguishAffineFeedbackFromThreeUntaggedReadouts
    (x y z a b u v : ℝ) (hxy : x<y) (hyz : y<z) (ha : a≠0) (hu : u≠0) :
    sameReadouts (a*x+b) (a*y+b) (a*z+b) (u*x+v) (u*y+v) (u*z+v) ↔
    (a=u ∧ b=v) ∨ (x+z=2*y ∧ u= -a ∧ v=b+a*(x+z)) := by sorry

end MindUpload.UntaggedFeedback
